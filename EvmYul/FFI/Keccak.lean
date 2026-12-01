/-
  Keccak-256 as Ethereum uses it: FIPS 202's Keccak[c = 512] with the padding from before SHA-3
  took a domain byte, `0x01`, then zeros, then `0x80` in the last byte of the last block.

  The state is 25 lanes of 64 bits, and lane `x + 5 * y` holds column `x` of row `y`.
  Bytes load into lanes little-endian.
-/
namespace ffi.Keccak

/-- The sponge's rate in bytes: 1600 bits of state less 512 of capacity. -/
def rate : Nat := 136

/-- ι's constant for each of the 24 rounds. -/
def roundConstants : Vector UInt64 24 := #v[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

/-- ρ's rotation of lane `x + 5 * y`. -/
def rotations : Vector Nat 25 := #v[
   0,  1, 62, 28, 27,
  36, 44,  6, 55, 20,
   3, 10, 43, 25, 39,
  41, 45, 15, 21,  8,
  18,  2, 61, 56, 14
]

def rotl (x : UInt64) (n : Nat) : UInt64 :=
  UInt64.ofBitVec (x.toBitVec.rotateLeft n)

/-- θ: each lane takes the parity of the columns on either side, the right one rotated by 1. -/
def theta (a : Vector UInt64 25) : Vector UInt64 25 :=
  let c : Vector UInt64 5 := .ofFn fun x =>
    a[x.val] ^^^ a[x.val + 5] ^^^ a[x.val + 10] ^^^ a[x.val + 15] ^^^ a[x.val + 20]
  .ofFn fun i => a[i] ^^^ c[(i.val % 5 + 4) % 5] ^^^ rotl c[(i.val % 5 + 1) % 5] 1

/--
  ρ and π: lane `(x, y)` rotates by its offset and moves to `(y, 2x + 3y)`. So lane `(x', y')`
  comes from `(x' + 3y', x')`.
-/
def rhoPi (a : Vector UInt64 25) : Vector UInt64 25 :=
  .ofFn fun i =>
    let j := (i.val % 5 + 3 * (i.val / 5)) % 5 + 5 * (i.val % 5)
    rotl a[j] rotations[j]

/-- χ: each lane takes the AND of the next lane's complement and the one after, in its row. -/
def chi (b : Vector UInt64 25) : Vector UInt64 25 :=
  .ofFn fun i =>
    let row := 5 * (i.val / 5)
    b[i] ^^^ (~~~b[row + (i.val % 5 + 1) % 5] &&& b[row + (i.val % 5 + 2) % 5])

/-- ι: lane 0 takes the round's constant. -/
def iota (a : Vector UInt64 25) (rc : UInt64) : Vector UInt64 25 :=
  a.set 0 (a[0] ^^^ rc)

def round (a : Vector UInt64 25) (rc : UInt64) : Vector UInt64 25 :=
  iota (chi (rhoPi (theta a))) rc

/-- Keccak-f[1600]. -/
def keccakF (a : Vector UInt64 25) : Vector UInt64 25 :=
  Fin.foldl 24 (fun a r => round a roundConstants[r]) a

/-- The 8 bytes at `start`, little-endian. -/
def lane (b : ByteArray) (start : Nat) : UInt64 :=
  Fin.foldl 8 (fun v k => v ||| (b[start + k.val]!.toUInt64 <<< (8 * k.val).toUInt64)) 0

/-- XORs the block at `start` into the first `rate / 8` lanes, then permutes. -/
def absorb (a : Vector UInt64 25) (b : ByteArray) (start : Nat) : Vector UInt64 25 :=
  keccakF (.ofFn fun i => if i.val < rate / 8 then a[i] ^^^ lane b (start + 8 * i.val) else a[i])

/-- Appends `0x01` and zeros up to a whole block, then sets the top bit of the last byte. -/
def pad (input : ByteArray) : ByteArray :=
  let out := input.push 0x01 ++ ⟨Array.replicate (rate - 1 - input.size % rate) 0⟩
  out.set! (out.size - 1) (out.get! (out.size - 1) ||| 0x80)

/-- The first 32 bytes of the state, little-endian. -/
def squeeze (a : Vector UInt64 25) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 32 => (a[i.val / 8] >>> (8 * (i.val % 8)).toUInt64).toUInt8⟩

def hash (input : ByteArray) : ByteArray :=
  let p := pad input
  squeeze (Fin.foldl (p.size / rate) (fun a k => absorb a p (rate * k.val)) (.replicate 25 0))

private def hex (b : ByteArray) : String :=
  b.foldl (fun s x => s ++ String.ofList (Nat.toDigits 16 (x.toNat + 256)).tail) ""

private def sample (n : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => (i.val % 251).toUInt8⟩

-- Each length below, or at, or past a block boundary.
#guard hex (hash .empty) == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
#guard hex (hash "abc".toUTF8) == "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
#guard hex (hash (sample 1)) == "bc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a"
#guard hex (hash (sample 135)) == "cbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62"
#guard hex (hash (sample 136)) == "7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e"
#guard hex (hash (sample 137)) == "ac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db"
#guard hex (hash (sample 271)) == "27eceb59ebc3dc8a04a5b135be641591a7278540e4556a2ba9f408194e666ec3"
#guard hex (hash (sample 272)) == "8e2476e65823b24d96ebe239f2c1534cdf763e689e2410c3b1cb0c74e6177bfc"
#guard hex (hash (sample 273)) == "3f02f134370e4debb95140ef49ddd3aed8c65ff1ed83a43f1b269421f179c5f9"

end ffi.Keccak

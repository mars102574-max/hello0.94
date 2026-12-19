import Direct300.Schedule

namespace Direct300.S9347

def slice : Slice := ⟨32023271367, 32026544516, 108823169429, 108834813381, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204572 := by decide +kernel

def plan : Schedule 32023271367 32026544516 108823169429 108834813381 :=
  .leaf slice bounds.1

end Direct300.S9347

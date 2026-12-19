import Direct300.Schedule

namespace Direct300.S6713

def slice : Slice := ⟨23343626567, 23346946671, 78153006693, 78164650643, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207507 := by decide +kernel

def plan : Schedule 23343626567 23346946671 78153006693 78164650643 :=
  .leaf slice bounds.1

end Direct300.S6713

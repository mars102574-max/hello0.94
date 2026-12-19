import Direct300.Schedule

namespace Direct300.S7820

def slice : Slice := ⟨27006584804, 27009883093, 91042858686, 91054502636, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206144 := by decide +kernel

def plan : Schedule 27006584804 27009883093 91042858686 91054502636 :=
  .leaf slice bounds.1

end Direct300.S7820

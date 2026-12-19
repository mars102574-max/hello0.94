import Direct300.Schedule

namespace Direct300.S4988

def slice : Slice := ⟨17581109375, 17584472746, 58067193970, 58078837919, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210211 := by decide +kernel

def plan : Schedule 17581109375 17584472746 58067193970 58078837919 :=
  .leaf slice bounds.1

end Direct300.S4988

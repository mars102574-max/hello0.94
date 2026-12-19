import Direct300.Schedule

namespace Direct300.S8018

def slice : Slice := ⟨27659295007, 27662589748, 93348360671, 93360004617, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205922 := by decide +kernel

def plan : Schedule 27659295007 27662589748 93348360671 93360004617 :=
  .leaf slice bounds.1

end Direct300.S8018

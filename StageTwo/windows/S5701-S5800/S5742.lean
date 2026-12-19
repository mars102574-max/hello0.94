import Direct300.Schedule

namespace Direct300.S5742

def slice : Slice := ⟨20109120789, 20112463516, 66846731823, 66858375771, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208921 := by decide +kernel

def plan : Schedule 20109120789 20112463516 66846731823 66858375771 :=
  .leaf slice bounds.1

end Direct300.S5742

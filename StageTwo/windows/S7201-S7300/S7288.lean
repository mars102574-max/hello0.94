import Direct300.Schedule

namespace Direct300.S7288

def slice : Slice := ⟨25249254971, 25252563294, 84848277603, 84859921551, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206771 := by decide +kernel

def plan : Schedule 25249254971 25252563294 84848277603 84859921551 :=
  .leaf slice bounds.1

end Direct300.S7288

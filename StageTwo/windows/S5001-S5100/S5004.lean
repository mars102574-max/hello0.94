import Direct300.Schedule

namespace Direct300.S5004

def slice : Slice := ⟨17634919769, 17638282668, 58253497159, 58265141109, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210182 := by decide +kernel

def plan : Schedule 17634919769 17638282668 58253497159 58265141109 :=
  .leaf slice bounds.1

end Direct300.S5004

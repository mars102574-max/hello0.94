import Direct300.Schedule

namespace Direct300.S7265

def slice : Slice := ⟨25173158119, 25176466894, 84580466767, 84592110717, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206799 := by decide +kernel

def plan : Schedule 25173158119 25176466894 84580466767 84592110717 :=
  .leaf slice bounds.1

end Direct300.S7265

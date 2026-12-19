import Direct300.Schedule

namespace Direct300.S6472

def slice : Slice := ⟨22542848392, 22546173764, 75346814886, 75358458839, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207836 := by decide +kernel

def plan : Schedule 22542848392 22546173764 75346814886 75358458839 :=
  .leaf slice bounds.1

end Direct300.S6472

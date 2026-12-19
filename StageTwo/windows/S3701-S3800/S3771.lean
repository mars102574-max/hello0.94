import Direct300.Schedule

namespace Direct300.S3771

def slice : Slice := ⟨13463551261, 13466956708, 43895871531, 43907516537, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212841 := by decide +kernel

def plan : Schedule 13463551261 13466956708 43895871531 43907516537 :=
  .leaf slice bounds.1

end Direct300.S3771

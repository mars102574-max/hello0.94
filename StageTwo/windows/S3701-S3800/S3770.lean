import Direct300.Schedule

namespace Direct300.S3770

def slice : Slice := ⟨13460145773, 13463551261, 43884226520, 43895871531, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212843 := by decide +kernel

def plan : Schedule 13460145773 13463551261 43884226520 43895871531 :=
  .leaf slice bounds.1

end Direct300.S3770

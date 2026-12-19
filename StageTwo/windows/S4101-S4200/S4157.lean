import Direct300.Schedule

namespace Direct300.S4157

def slice : Slice := ⟨14775180299, 14778571078, 48390845168, 48402490179, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211924 := by decide +kernel

def plan : Schedule 14775180299 14778571078 48390845168 48402490179 :=
  .leaf slice bounds.1

end Direct300.S4157

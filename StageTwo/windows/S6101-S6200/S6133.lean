import Direct300.Schedule

namespace Direct300.S6133

def slice : Slice := ⟨21414237692, 21417570844, 71399516041, 71411159990, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208322 := by decide +kernel

def plan : Schedule 21414237692 21417570844 71399516041 71411159990 :=
  .leaf slice bounds.1

end Direct300.S6133

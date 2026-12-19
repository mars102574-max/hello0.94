import Direct300.Schedule

namespace Direct300.S4158

def slice : Slice := ⟨14778571078, 14781961820, 48402490179, 48414135188, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211922 := by decide +kernel

def plan : Schedule 14778571078 14781961820 48402490179 48414135188 :=
  .leaf slice bounds.1

end Direct300.S4158

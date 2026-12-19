import Direct300.Schedule

namespace Direct300.S6190

def slice : Slice := ⟨21604189751, 21607521563, 72063221155, 72074865107, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208239 := by decide +kernel

def plan : Schedule 21604189751 21607521563 72063221155 72074865107 :=
  .leaf slice bounds.1

end Direct300.S6190

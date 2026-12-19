import Direct300.Schedule

namespace Direct300.S4147

def slice : Slice := ⟨14741270529, 14744661669, 48274395075, 48286040085, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211947 := by decide +kernel

def plan : Schedule 14741270529 14744661669 48274395075 48286040085 :=
  .leaf slice bounds.1

end Direct300.S4147

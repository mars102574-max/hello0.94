import Direct300.Schedule

namespace Direct300.S2546

def slice : Slice := ⟨9257474257, 9260940115, 29630734979, 29642379988, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216617 := by decide +kernel

def plan : Schedule 9257474257 9260940115 29630734979 29642379988 :=
  .leaf slice bounds.1

end Direct300.S2546

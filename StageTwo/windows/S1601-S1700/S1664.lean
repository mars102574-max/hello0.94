import Direct300.Schedule

namespace Direct300.S1664

def slice : Slice := ⟨6172948552, 6176482227, 19359836665, 19371481674, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220855 := by decide +kernel

def plan : Schedule 6172948552 6176482227 19359836665 19371481674 :=
  .leaf slice bounds.1

end Direct300.S1664

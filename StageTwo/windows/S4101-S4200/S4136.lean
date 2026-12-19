import Direct300.Schedule

namespace Direct300.S4136

def slice : Slice := ⟨14703965606, 14707357143, 48146299972, 48157944980, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211972 := by decide +kernel

def plan : Schedule 14703965606 14707357143 48146299972 48157944980 :=
  .leaf slice bounds.1

end Direct300.S4136

import Direct300.Schedule

namespace Direct300.S1740

def slice : Slice := ⟨6441233995, 6444760427, 20244857379, 20256502390, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220402 := by decide +kernel

def plan : Schedule 6441233995 6444760427 20244857379 20256502390 :=
  .leaf slice bounds.1

end Direct300.S1740

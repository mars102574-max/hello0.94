import Direct300.Schedule

namespace Direct300.S2218

def slice : Slice := ⟨8117190515, 8120678084, 25811171885, 25822816896, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217974 := by decide +kernel

def plan : Schedule 8117190515 8120678084 25811171885 25822816896 :=
  .leaf slice bounds.1

end Direct300.S2218

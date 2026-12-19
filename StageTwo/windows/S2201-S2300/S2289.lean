import Direct300.Schedule

namespace Direct300.S2289

def slice : Slice := ⟨8364632453, 8368115038, 26637967555, 26649612565, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217662 := by decide +kernel

def plan : Schedule 8364632453 8368115038 26637967555 26649612565 :=
  .leaf slice bounds.1

end Direct300.S2289

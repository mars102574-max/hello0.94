import Direct300.Schedule

namespace Direct300.S2290

def slice : Slice := ⟨8368115038, 8371597555, 26649612565, 26661257577, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217658 := by decide +kernel

def plan : Schedule 8368115038 8371597555 26649612565 26661257577 :=
  .leaf slice bounds.1

end Direct300.S2290

import Direct300.Schedule

namespace Direct300.S8091

def slice : Slice := ⟨27899764860, 27903058318, 94198368977, 94210012927, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205842 := by decide +kernel

def plan : Schedule 27899764860 27903058318 94198368977 94210012927 :=
  .leaf slice bounds.1

end Direct300.S8091

import Direct300.Schedule

namespace Direct300.S4241

def slice : Slice := ⟨15059880902, 15063268684, 49369025961, 49380670969, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211737 := by decide +kernel

def plan : Schedule 15059880902 15063268684 49369025961 49380670969 :=
  .leaf slice bounds.1

end Direct300.S4241

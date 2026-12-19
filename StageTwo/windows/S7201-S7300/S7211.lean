import Direct300.Schedule

namespace Direct300.S7211

def slice : Slice := ⟨24994454989, 24997764830, 83951693500, 83963337450, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206866 := by decide +kernel

def plan : Schedule 24994454989 24997764830 83951693500 83963337450 :=
  .leaf slice bounds.1

end Direct300.S7211

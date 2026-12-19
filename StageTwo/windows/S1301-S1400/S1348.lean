import Direct300.Schedule

namespace Direct300.S1348

def slice : Slice := ⟨5051039151, 5054607381, 15680013683, 15691658693, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223015 := by decide +kernel

def plan : Schedule 5051039151 5054607381 15680013683 15691658693 :=
  .leaf slice bounds.1

end Direct300.S1348

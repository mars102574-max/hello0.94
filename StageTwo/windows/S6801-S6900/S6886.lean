import Direct300.Schedule

namespace Direct300.S6886

def slice : Slice := ⟨23917688662, 23921005110, 80167409940, 80179053891, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207278 := by decide +kernel

def plan : Schedule 23917688662 23921005110 80167409940 80179053891 :=
  .leaf slice bounds.1

end Direct300.S6886

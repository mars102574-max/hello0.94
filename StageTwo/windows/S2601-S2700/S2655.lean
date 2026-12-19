import Direct300.Schedule

namespace Direct300.S2655

def slice : Slice := ⟨9634896536, 9638355848, 30900041007, 30911686018, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216207 := by decide +kernel

def plan : Schedule 9634896536 9638355848 30900041007 30911686018 :=
  .leaf slice bounds.1

end Direct300.S2655

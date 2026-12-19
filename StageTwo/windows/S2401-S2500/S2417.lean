import Direct300.Schedule

namespace Direct300.S2417

def slice : Slice := ⟨8809853533, 8813327545, 28128528764, 28140173773, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217126 := by decide +kernel

def plan : Schedule 8809853533 8813327545 28128528764 28140173773 :=
  .leaf slice bounds.1

end Direct300.S2417

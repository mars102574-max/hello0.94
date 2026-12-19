import Direct300.Schedule

namespace Direct300.S6632

def slice : Slice := ⟨23074626676, 23077948527, 77209846791, 77221490742, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207616 := by decide +kernel

def plan : Schedule 23074626676 23077948527 77209846791 77221490742 :=
  .leaf slice bounds.1

end Direct300.S6632

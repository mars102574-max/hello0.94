import Direct300.Schedule

namespace Direct300.S2480

def slice : Slice := ⟨9028590456, 9032060428, 28862164359, 28873809368, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216874 := by decide +kernel

def plan : Schedule 9028590456 9032060428 28862164359 28873809368 :=
  .leaf slice bounds.1

end Direct300.S2480

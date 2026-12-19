import Direct300.Schedule

namespace Direct300.S1570

def slice : Slice := ⟨5840337736, 5843880886, 18265205779, 18276850787, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221447 := by decide +kernel

def plan : Schedule 5840337736 5843880886 18265205779 18276850787 :=
  .leaf slice bounds.1

end Direct300.S1570

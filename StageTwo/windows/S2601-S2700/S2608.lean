import Direct300.Schedule

namespace Direct300.S2608

def slice : Slice := ⟨9472242250, 9475704347, 30352725567, 30364370574, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216382 := by decide +kernel

def plan : Schedule 9472242250 9475704347 30352725567 30364370574 :=
  .leaf slice bounds.1

end Direct300.S2608

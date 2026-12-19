import Direct300.Schedule

namespace Direct300.S1652

def slice : Slice := ⟨6130536812, 6134071663, 19220096552, 19231741559, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220929 := by decide +kernel

def plan : Schedule 6130536812 6134071663 19220096552 19231741559 :=
  .leaf slice bounds.1

end Direct300.S1652

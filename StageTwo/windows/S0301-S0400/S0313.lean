import Direct300.Schedule

namespace Direct300.S0313

def slice : Slice := ⟨1261118150, 1264950148, 3636398597, 3648058862, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 239500 := by decide +kernel

def plan : Schedule 1261118150 1264950148 3636398597 3648058862 :=
  .leaf slice bounds.1

end Direct300.S0313

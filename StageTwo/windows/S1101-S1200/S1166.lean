import Direct300.Schedule

namespace Direct300.S1166

def slice : Slice := ⟨4399578936, 4403167326, 13560987083, 13572619054, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224275 := by decide +kernel

def plan : Schedule 4399578936 4403167326 13560987083 13572619054 :=
  .leaf slice bounds.1

end Direct300.S1166

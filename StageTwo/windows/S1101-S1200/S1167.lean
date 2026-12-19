import Direct300.Schedule

namespace Direct300.S1167

def slice : Slice := ⟨4403167326, 4406755571, 13572619054, 13584251021, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 224266 := by decide +kernel

def plan : Schedule 4403167326 4406755571 13572619054 13584251021 :=
  .leaf slice bounds.1

end Direct300.S1167

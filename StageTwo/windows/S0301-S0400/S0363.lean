import Direct300.Schedule

namespace Direct300.S0363

def slice : Slice := ⟨1452013020, 1455817016, 4219411908, 4231072177, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 237750 := by decide +kernel

def plan : Schedule 1452013020 1455817016 4219411908 4231072177 :=
  .leaf slice bounds.1

end Direct300.S0363

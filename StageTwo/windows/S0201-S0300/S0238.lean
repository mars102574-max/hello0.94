import Direct300.Schedule

namespace Direct300.S0238

def slice : Slice := ⟨971809173, 975694025, 2761878624, 2773538890, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 242804 := by decide +kernel

def plan : Schedule 971809173 975694025 2761878624 2773538890 :=
  .leaf slice bounds.1

end Direct300.S0238

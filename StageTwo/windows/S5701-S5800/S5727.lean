import Direct300.Schedule

namespace Direct300.S5727

def slice : Slice := ⟨20058976827, 20062319935, 66672072583, 66683716529, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208945 := by decide +kernel

def plan : Schedule 20058976827 20062319935 66672072583 66683716529 :=
  .leaf slice bounds.1

end Direct300.S5727

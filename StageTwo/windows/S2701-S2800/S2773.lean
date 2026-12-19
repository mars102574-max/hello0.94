import Direct300.Schedule

namespace Direct300.S2773

def slice : Slice := ⟨10042696331, 10046148877, 32274152120, 32285797131, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215785 := by decide +kernel

def plan : Schedule 10042696331 10046148877 32274152120 32285797131 :=
  .leaf slice bounds.1

end Direct300.S2773

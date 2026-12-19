import Direct300.Schedule

namespace Direct300.S6113

def slice : Slice := ⟨21347569685, 21350903311, 71166637050, 71178281001, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208352 := by decide +kernel

def plan : Schedule 21347569685 21350903311 71166637050 71178281001 :=
  .leaf slice bounds.1

end Direct300.S6113

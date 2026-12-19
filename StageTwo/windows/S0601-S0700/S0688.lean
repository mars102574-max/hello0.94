import Direct300.Schedule

namespace Direct300.S0688

def slice : Slice := ⟨2664716476, 2668395384, 8000905604, 8012537576, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 229932 := by decide +kernel

def plan : Schedule 2664716476 2668395384 8000905604 8012537576 :=
  .leaf slice bounds.1

end Direct300.S0688

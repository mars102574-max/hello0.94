import Direct300.Schedule

namespace Direct300.S2968

def slice : Slice := ⟨10714909545, 10718351569, 34544928959, 34556573968, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215127 := by decide +kernel

def plan : Schedule 10714909545 10718351569 34544928959 34556573968 :=
  .leaf slice bounds.1

end Direct300.S2968

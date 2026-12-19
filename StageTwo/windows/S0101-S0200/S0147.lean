import Direct300.Schedule

namespace Direct300.S0147

def slice : Slice := ⟨614420328, 618397699, 1701346772, 1712995284, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 248586 := by decide +kernel

def plan : Schedule 614420328 618397699 1701346772 1712995284 :=
  .leaf slice bounds.1

end Direct300.S0147

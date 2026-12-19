import Direct300.Schedule

namespace Direct300.S8192

def slice : Slice := ⟨28232316126, 28235607829, 95374407864, 95386051817, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205732 := by decide +kernel

def plan : Schedule 28232316126 28235607829 95374407864 95386051817 :=
  .leaf slice bounds.1

end Direct300.S8192

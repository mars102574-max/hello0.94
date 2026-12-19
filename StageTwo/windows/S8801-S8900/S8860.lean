import Direct300.Schedule

namespace Direct300.S8860

def slice : Slice := ⟨30427435240, 30430715890, 103152566070, 103164210017, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205041 := by decide +kernel

def plan : Schedule 30427435240 30430715890 103152566070 103164210017 :=
  .leaf slice bounds.1

end Direct300.S8860

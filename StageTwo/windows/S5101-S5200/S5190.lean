import Direct300.Schedule

namespace Direct300.S5190

def slice : Slice := ⟨18259918517, 18263276041, 60419271751, 60430915698, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209846 := by decide +kernel

def plan : Schedule 18259918517 18263276041 60419271751 60430915698 :=
  .leaf slice bounds.1

end Direct300.S5190

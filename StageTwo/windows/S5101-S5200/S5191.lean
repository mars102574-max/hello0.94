import Direct300.Schedule

namespace Direct300.S5191

def slice : Slice := ⟨18263276041, 18266633537, 60430915698, 60442559648, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209844 := by decide +kernel

def plan : Schedule 18263276041 18266633537 60430915698 60442559648 :=
  .leaf slice bounds.1

end Direct300.S5191

import Direct300.Schedule

namespace Direct300.S4290

def slice : Slice := ⟨15225840921, 15229226986, 49939631422, 49951276434, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211630 := by decide +kernel

def plan : Schedule 15225840921 15229226986 49939631422 49951276434 :=
  .leaf slice bounds.1

end Direct300.S4290

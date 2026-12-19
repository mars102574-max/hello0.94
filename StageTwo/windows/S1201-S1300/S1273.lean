import Direct300.Schedule

namespace Direct300.S1273

def slice : Slice := ⟨4783064332, 4786642069, 14806637978, 14818282986, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223609 := by decide +kernel

def plan : Schedule 4783064332 4786642069 14806637978 14818282986 :=
  .leaf slice bounds.1

end Direct300.S1273

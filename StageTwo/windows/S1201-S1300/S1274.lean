import Direct300.Schedule

namespace Direct300.S1274

def slice : Slice := ⟨4786642069, 4790219676, 14818282986, 14829927996, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223601 := by decide +kernel

def plan : Schedule 4786642069 4790219676 14818282986 14829927996 :=
  .leaf slice bounds.1

end Direct300.S1274

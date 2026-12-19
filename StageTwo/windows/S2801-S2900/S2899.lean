import Direct300.Schedule

namespace Direct300.S2899

def slice : Slice := ⟨10477283181, 10480728840, 33741423306, 33753068317, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215354 := by decide +kernel

def plan : Schedule 10477283181 10480728840 33741423306 33753068317 :=
  .leaf slice bounds.1

end Direct300.S2899

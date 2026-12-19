import Direct300.Schedule

namespace Direct300.S1141

def slice : Slice := ⟨4309822145, 4313414168, 13270187844, 13281819813, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224502 := by decide +kernel

def plan : Schedule 4309822145 4313414168 13270187844 13281819813 :=
  .leaf slice bounds.1

end Direct300.S1141

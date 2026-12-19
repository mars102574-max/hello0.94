import Direct300.Schedule

namespace Direct300.S3443

def slice : Slice := ⟨12344329996, 12347749254, 40076308436, 40087953447, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213704 := by decide +kernel

def plan : Schedule 12344329996 12347749254 40076308436 40087953447 :=
  .leaf slice bounds.1

end Direct300.S3443

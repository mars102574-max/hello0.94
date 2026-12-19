import Direct300.Schedule

namespace Direct300.S1477

def slice : Slice := ⟨5510359772, 5513912926, 17182219900, 17193864912, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 222073 := by decide +kernel

def plan : Schedule 5510359772 5513912926 17182219900 17193864912 :=
  .leaf slice bounds.1

end Direct300.S1477

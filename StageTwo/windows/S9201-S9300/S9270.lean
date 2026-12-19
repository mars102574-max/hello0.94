import Direct300.Schedule

namespace Direct300.S9270

def slice : Slice := ⟨31771193870, 31774468176, 107926585326, 107938229276, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204645 := by decide +kernel

def plan : Schedule 31771193870 31774468176 107926585326 107938229276 :=
  .leaf slice bounds.1

end Direct300.S9270

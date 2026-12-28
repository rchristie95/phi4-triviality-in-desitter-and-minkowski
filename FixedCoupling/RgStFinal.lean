import FixedCoupling.RgStA1
import FixedCoupling.RgStA1b
import FixedCoupling.RgStA2
import FixedCoupling.RgStA3
import FixedCoupling.RgStA4
import FixedCoupling.RgStA5
import FixedCoupling.RgStB1
import FixedCoupling.RgStB3b
import FixedCoupling.RgStB4a
import FixedCoupling.RgStB4c
import FixedCoupling.RgStB5a
import FixedCoupling.RgStB5b
import FixedCoupling.RgStC3
import FixedCoupling.RgStC3b
import FixedCoupling.RgStC4
import FixedCoupling.RgStC5
import FixedCoupling.RgStC6b
import FixedCoupling.RgStC6c
import FixedCoupling.RgStD1c
import FixedCoupling.RgStD2
import FixedCoupling.RgStD2b
import FixedCoupling.RgStD3
import FixedCoupling.RgStD4b
import FixedCoupling.RgStD6
import FixedCoupling.RgStD7c
import FixedCoupling.RgStD8
import FixedCoupling.RgStD8b
import FixedCoupling.RgStD8c
import FixedCoupling.RgStD9
import FixedCoupling.RgStD9b
import FixedCoupling.RgStE1
import FixedCoupling.RgStE2
import FixedCoupling.RgStE4
import FixedCoupling.RgStE5
import FixedCoupling.RgStE6
import FixedCoupling.RgStF1b
import FixedCoupling.RgStF2
import FixedCoupling.RgStF3
import FixedCoupling.RgStF4b
import FixedCoupling.RgStF4c
import FixedCoupling.RgStF5
import FixedCoupling.RgStF7
import FixedCoupling.RgStF7b
import FixedCoupling.RgStF7c
import FixedCoupling.RgStF7d
import FixedCoupling.RgStG1b
import FixedCoupling.RgStG3b
import FixedCoupling.RgStG4
import FixedCoupling.RgStG4b
import FixedCoupling.RgStG8b
import FixedCoupling.RgStG9
import FixedCoupling.RgStG9b
import FixedCoupling.RgStG9c
import FixedCoupling.RgStH4b
import FixedCoupling.RgStH5
import FixedCoupling.RgStH6
import FixedCoupling.RgStH7b
import FixedCoupling.RgStH7d
import FixedCoupling.RgStH7e
import FixedCoupling.RgStH8
import FixedCoupling.RgStH8c
import FixedCoupling.RgStH8h
import FixedCoupling.RgStH8p
import FixedCoupling.RgStSpec9
/-!
# prop:step, assembled

The theorems of the eight packages are applied to each other. No hypothesis is left.
-/
namespace Rg
/-- **Proposition `prop:step`** for the actual renormalisation map; the statement is `st_PropStep` in `RgStDef3`. -/
theorem st_propStep : st_PropStep := by
  have h1f : Spec1f := st_1f
  have h2a : Spec2a := st_2a
  have h2b : Spec2b := st_2b
  have h1a : Spec1a := st_1a
  have h1b : Spec1b := st_1b
  have h1c : Spec1c := st_1c
  have h1d : Spec1d := st_1d
  have h1e : Spec1e := st_1e
  have h1j : Spec1j := st_1j
  have h2c : Spec2c := st_2c h1a h1b h1d h1j
  have h1h : Spec1h := st_1h
  have h3j : Spec3j := st_3j
  have h2i : Spec2i := st_2i h1a h1b h1e h1j h3j
  have h3f : Spec3f := st_3f
  have h2d : Spec2d := st_2d h1a h1b h1c h1d h1e h1f h1h h2c h2i h3f h3j
  have h2e : Spec2e := st_2e h1a h1b h1c h1d
  have h2g : Spec2g := st_2g h1a h1b h1c h1d h1e h1f h1j h2c h2d h2e h2i h3j
  have h1g : Spec1g := st_1g
  have h2f : Spec2f := st_2f h1a h1c h1e h2d h2e
  have h3d : Spec3d := st_3d h1j
  have h4f : Spec4f := st_4f h1j h2e h2f
  have h4m : Spec4m := st_4m
  have h3g : Spec3g := st_3g h1a h1g h1j h2a h2e h2f h3d h4f h4m
  have h4a : Spec4a := st_4a h1f h2a h2b h2g h3g
  have h4b : Spec4b := st_4b h1f h2a h2b h2g h3g
  have h3h : Spec3h := st_3h h1a h1g h1j h2a h2b h2e h2f h3d h4f h4m
  have h4e : Spec4e := st_4e h2e h2f
  have h6e : Spec6e := st_6e h1a h2e
  have h5d : Spec5d := st_5d
  have h6f : Spec6f := st_6f h1a h2a h2e h5d
  have h7a : Spec7a := st_7a h1a h1g h1j h2a h2b h2e h2f h3g h3h h4b h4e h6e h6f
  have h5c : Spec5c := st_5c
  have h4c : Spec4c := st_4c
  have h4d : Spec4d := st_4d
  have h4g : Spec4g := st_4g h1f h2a h2b h2g
  have h5h : Spec5h := st_5h
  have h7p : Spec7p := st_7p h1j h2b h2e h2f h4c h4d h4e h4g h5h h6f
  have h7b : Spec7b := st_7b h5c h6f h7p
  have h6a : Spec6a := st_6a
  have hT_int : SpecT_int := st_T_int h4a h4b h7a h7b h6a
  have h6g : Spec6g := st_6g h1a h2a h2e h5d
  have hT_adm : SpecT_adm := st_T_adm h4a h4b h7a h7b h6e h6g
  have h5e : Spec5e := st_5e
  have h6b : Spec6b := st_6b h5e
  have h6c : Spec6c := st_6c h1a h2a
  have h6d : Spec6d := st_6d h6c
  have hT_exact : SpecT_exact := st_T_exact h4a h4b h7a h7b h6a h6b h6d h6e h6f
  have h1k : Spec1k := st_1k
  have h4k : Spec4k := st_4k h1g h1k h2a h2e h2f
  have h4l : Spec4l := st_4l h1j
  have h5g : Spec5g := st_5g
  have h4j : Spec4j := st_4j h2e h2f
  have h2h : Spec2h := st_2h h1a h1b h1c h1d h1f h2c h2i
  have h4i : Spec4i := st_4i h2e h2f
  have h5f : Spec5f := st_5f
  have h7e : Spec7e := st_7e h2b h2h h4i h5f h6f
  have h5a : Spec5a := st_5a
  have h5b : Spec5b := st_5b
  have h7c : Spec7c := st_7c h4i h5a h5b h5c h5f h6f h7p
  have h1i : Spec1i := st_1i
  have h7d : Spec7d := st_7d h1a h1b h1c h1d h1f h1g h1i h1j h2b h2c h2e h2f h2g h2i h4c h4d h4g h4i h5a h5b h5c h5f h5h h6f
  have h7f : Spec7f := st_7f h6f h7b h7c h7d
  have h7g : Spec7g := st_7g h2h h4j h6f h6g h7b h7e h7f
  have h7h : Spec7h := st_7h h4j h6f h6g h7b h7g
  have h7i : Spec7i := st_7i h4k h4l h5g h6f h6g h7b h7h
  have h7j : Spec7j := st_rough_input h4b h7a h7i
  have hT_bdD : SpecT_bdD := st_T_bdD h1a h1g h2a h2e h4a h4b h6e h6g h7a h7b h7j h7p
  have h8b : Spec8b := st_8b h1a h1g h2a h2e h7b h7p
  have h3b : Spec3b := st_3b
  have h3c : Spec3c := st_3c h2e
  have h3e : Spec3e := st_3e
  have h8e : Spec8e := st_8e h1a h1g h1j h1k h2a h2e h3b h3c h3e h4e
  have h8f : Spec8f := st_8f h1a h2b h2e h2f h3g h4e
  have h8l : Spec8l := st_8l h1a h1g h1k h2a h2e h3d h4e h4f h8f
  have h8g : Spec8g := st_8g h1a h2e h4i h5c h5f h5h h6f h7b h7c h8e h8f h8l
  have h8h : Spec8h := st_8h h1a h1g h2a h2e h2h h4j h4k h4l h5g h6f h6g h7b h7e h7f h7g h7h h8b h8g h8l
  have h8i : Spec8i := st_8i h3g h4b h6g h7b h7i h8b
  have h8j : Spec8j := st_8j h1g h2a h2e h3g h4b h6g h7a h7b h7i h8b h8h h8i h8l
  have hT_contr : SpecT_contr := st_T_contr h4a h8j hT_bdD
  have hT_bdK : SpecT_bdK := st_T_bdK h4a h7j hT_bdD hT_contr
  have hT_bdV : SpecT_bdV := st_T_bdV h1f h1g h2a h2b h2g h3g
  have hT_W : SpecT_W := st_T_W h2b h2f h4m
  have hT_locV : SpecT_locV := st_T_locV h1a h1b h1c h1d h2a
  have hT_locK : SpecT_locK := st_T_locK h1a h1b h1c h1d h2a
  have h6s : Spec6s := st_6s
  have h3i : Spec3i := st_3i h6s
  have hT_sym : SpecT_sym := st_T_sym h1a h2a h2e h3i h5d
  have hT_bg : SpecT_bg := st_T_bg h1a h2a h2e h3i h5d
  have hT_dfK : SpecT_dfK := st_T_dfK hT_bdD hT_contr
  have hT_dfV : SpecT_dfV := st_T_dfV h1f h1g h2a h2b h2g h3g
  exact st_assembly hT_int hT_adm hT_exact hT_bdK hT_bdV hT_bdD hT_contr hT_W hT_locV hT_locK hT_sym hT_bg hT_dfK hT_dfV
end Rg
